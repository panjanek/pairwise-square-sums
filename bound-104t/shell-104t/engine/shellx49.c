/*
 * s4.c -- search for sets of distinct positive integers whose pairwise sums are all squares,
 *         organised around 4-sets.
 *
 * Idea: a 4-set {a,b,c,d} has S = a+b+c+d and S = (a+b)+(c+d) = (a+c)+(b+d) = (a+d)+(b+c),
 * i.e. S has three representations as a sum of two squares.  Conversely, ANY three distinct
 * representations S = x1+(S-x1) = x2+(S-x2) = x3+(S-x3) (x_i squares) give the rational 4-set
 *     a = (x1+x2+x3-S)/2, b = (x1-x2-x3+S)/2, c = (-x1+x2-x3+S)/2, d = (-x1-x2+x3+S)/2
 * (two essentially different 4-sets per triple of representations).  So enumerating S together with
 * its representations gives EVERY 4-set with a+b+c+d < S_hi in ~linear time.
 * Each 4-set is then extended by one element e (e+a, e+b, e+c, e+d all squares) using
 *     e+a = u^2, e+b = w^2  =>  (u-w)(u+w) = a-b,
 * enumerating divisor pairs of a-b.  a-b = r1^2 - r2^2 for two known roots, so only r1-r2 and r1+r2
 * (below 2*sqrt(S)) are factored.  Two extensions e,f with e+f square => 6-set.
 *
 * Coverage: every 5-set whose four smallest elements sum to < S_hi, every 6-set whose four smallest
 * elements sum to < S_hi (so in particular every 6-set with a3 < S_hi/4, and every one with a1 < S_hi/4).
 *
 * build: gcc -O3 -march=native -o s4 s4.c -lm -lpthread
 *        With AVX2 and FMA the candidate roots are tested four at a time; without them the same
 *        exact tests run one root at a time.
 *        -DS4_AUDIT_COUNTERS also keeps the ext_sqrt counter of the engine of 2026-11-29 (roots that
 *        passed its residue filter), which makes checkpoints byte-identical with that engine at
 *        about three quarters of the speed.  Without the flag ext_sqrt counts the roots that reached
 *        the exact tests.  Result lines, the nine other counters and the capacity maxima are the
 *        same in both builds and the same as in that engine.
 *        -DS4_MODULAR_SIEVE skips extending fours whose four square-residue masks have no common
 *        fifth member. Its distinct checkpoint header protects its ext_cand/ext_sqrt work counts;
 *        the divisor capacity maximum may also fall. S4_AUDIT_COUNTERS always uses the original
 *        extension path and v1 checkpoints, including when both flags are set.
 * limit: S_hi <= 2^49 (checked at start; see S4_MAX_S); in practice S_hi <= 476,298,804,681,440,
 *        where the divisor-count table check stops the program.  This file is shell.c / shellx.c
 *        with that one limit raised from 2^48 (see the comment at S4_MAX_S); nothing else differs.
 * usage: ./s4 S_lo S_hi [threads=auto] [log2 chunk=20] [--out FILE] [--ckpt FILE] [--resume]
 *                                                     [--noext] [--verify] [--dump4 N] [--test-sixset]
 *        threads: omitted or 0 = number of online CPUs; when resuming, the checkpoint's thread count is used.
 *
 * Output lines (stdout, or --out FILE in append mode):
 *   5: [a1,a2,a3,a4,a5] S=...        a 5-set (largest first); each 5-set is reported exactly once
 *   M: [4-set] ext=[e,f,...] S=...   a 4-set contained in >= 2 different 5-sets (pseudo-solution)
 *   !!!!!!!! FOUND 6-SET: [...]      also written immediately + fsync to SIXSET_FOUND.txt and to stderr
 * Persistence: --ckpt FILE writes (atomically, every 5 s) the next chunk start of every thread plus the
 * cumulative counters; results already flushed to --out are fsynced before each checkpoint.  Restart
 * the identical command with --resume to continue; a chunk interrupted mid-way is redone (so a few
 * duplicate result lines are possible right after a crash; dedupe with sort -u).  A finished range is
 * marked DONE in the checkpoint and a --resume rerun exits at once.
 */
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <pthread.h>
#include <unistd.h>
#include <time.h>
#include <limits.h>
#include <stdatomic.h>
#if defined(__AVX2__) && defined(__FMA__)
#define S4_VECTOR 1
#include <immintrin.h>
#endif

/* Override only in the capacity-failure tests. Never truncate a census. */
#ifndef S4_MAX_REPS
#define S4_MAX_REPS 512
#endif
#ifndef S4_MAX_EXT
#define S4_MAX_EXT 64
#endif
#ifndef S4_MAX_DIVS
#define S4_MAX_DIVS 16384
#endif
/* Largest supported S_hi.  Below it every member, difference and candidate root (at most
   S_hi/2) is an integer below 2^53, hence exact in a double.  The double square root of a
   perfect square u*u+d is off by at most 1.5*2^-53 times the root, here below 2^-4 (0.047),
   so it rounds to the root.  The divisor count of an odd root sum fits 8 bits up to the root
   sum 43,648,605 = 3^3*5*7*11*13*17*19 (256 divisors): the table builder stops the program
   with a FATAL line for S_hi above 21,824,271^2 = 476,298,804,681,441, so that, not 2^49, is
   the working ceiling (a largest member up to 119T).  Roots stay below 2^25, root sums below
   2^26, sums of three squares below 2^51 in signed 64-bit arithmetic.  Reviewed for base sums
   up to 416T (METHOD.md, section 2, engine limit). */
#define S4_MAX_S (1ull<<49)

static void fatal(const char *message){
    fprintf(stderr,"FATAL: %s; this interval is NOT certified complete\n",message);
    fflush(stderr); exit(2);
}

typedef unsigned __int128 u128;
typedef uint64_t u64;
typedef int64_t  i64;
typedef uint32_t u32;

#if defined(S4_CAPPED_10T) || defined(S4_BAND_CAP)
#define S4_CAPPED
#ifdef S4_AUDIT_COUNTERS
#error The capped search has its own coverage and counter semantics
#endif
#define S4_USE_MODULAR_SIEVE
#ifdef S4_BAND_CAP
#if defined(S4_CAPPED_10T) || S4_BAND_LO < 0 || S4_BAND_LO >= S4_BAND_HI || S4_BAND_HI > S4_BAND_CAP-2
#error Invalid or overlapping capped configurations
#endif
#define S4_STR1(x) #x
#define S4_STR(x) S4_STR1(x)
/* SHELL ENGINE.  S4_BAND_LO = E and S4_BAND_HI = F.  The program lists every
   homogeneous five (one class 2 or 18 modulo 32, no multiple of three) whose two largest members
   u3 < u4 satisfy E < u3 and u4 <= F.  Its base four is {w1 < w2 < u3 < u4} with w1, w2 any two
   of the three smaller members; S = w1+w2+u3+u4.  Of the three complementary representations of
   S, one (the anchor) has its larger square u3+u4 in (2E, 2F), the other two have both squares
   above E.  Only those pairs are generated.  See METHOD.md. */
/* Layers: with S4_TOP_LO = G (E <= G < F) only fives with G < u4 <= F are listed, so that a
   shell (E, F] can be covered by successive layers.  Default G = E (the whole shell).
   Mod-3 rule (S4_SHELL_MOD3, on by default): no member is a multiple of three and two members
   that are 1 modulo 3 would sum to 2 modulo 3, so at most one member of a five is 1 modulo 3.
   Hence at least two of the three smaller members are 2 modulo 3, and the base built from those
   two has w1+w2 = 1 modulo 3: its anchor root p is not a multiple of three.  Only such bases are
   processed. */
#ifndef S4_TOP_LO
#define S4_TOP_LO S4_BAND_LO
#endif
#ifndef S4_SHELL_MOD3
#define S4_SHELL_MOD3 1
#endif
#if S4_TOP_LO < S4_BAND_LO || S4_TOP_LO >= S4_BAND_HI
#error Invalid layer
#endif
/* Exception mode (S4_SHELL_EXC).  Five integers that are 2 modulo 4 with all pair sums squares
   either share one class 2 or 18 modulo 32, or four of them do and the fifth is 14 modulo 16
   (ShellLargest.lean, two_classes).  This mode lists the fives of the second
   kind, none a multiple of three, with E < u3 and G < u4 <= F.  Its base four {w1, w2, u3, u4}
   holds the exceptional member (possible for every such five).  A sum of two regular members is
   4 modulo 32 (root 2 modulo 4), a sum with the exceptional member is 0 modulo 16 (root 0
   modulo 4); so S is 4 modulo 16 and every representation has one root of each kind.  The fifth
   member is regular; it is found from a difference of two regular members of the base.  The
   mod-3 rule is off, because the base is no longer free to avoid a member that is 1 modulo 3. */
#ifdef S4_SHELL_EXC
#if S4_SHELL_MOD3
#error The exception mode runs without the mod-3 rule
#endif
#define S4_SLOT_STEP 16
#define S4_SLOT_RESIDUE 4
#define S4_MODE_NAME "exc"
#else
#define S4_SLOT_STEP 32
#define S4_SLOT_RESIDUE 8
#define S4_MODE_NAME "hom"
#endif
#define S4_CHECKPOINT_HEADER "s4ckpt shell32-v3 " S4_MODE_NAME " " S4_STR(S4_BAND_LO) "/" S4_STR(S4_TOP_LO) "/" S4_STR(S4_BAND_HI) "/" S4_STR(S4_SHELL_MOD3)
#define MEMBER_CAP S4_BAND_CAP
#define BASE_MAX S4_BAND_HI
#define SQUARE_CAP (2ull*BASE_MAX-1)
#define CAPPED_SUM_END (4ull*BASE_MAX-5)
#define EVEN_SUM_END CAPPED_SUM_END
#else
#define S4_CHECKPOINT_HEADER "s4ckpt cap10t8-v1"
#define MEMBER_CAP 10000000000000ull
#define BASE_MAX (MEMBER_CAP-2)
#define SQUARE_CAP 19903658723154ull
#define EVEN_SUM_END 35550000000000ull
#define CAPPED_SUM_END 35920000000000ull
#endif
static time_t stop_at;
/* For the two exclusive endpoints see PrimitiveCensus.lean in the folder lean of
   this package. */
static int eligible_sum(u64 s){
    return s<CAPPED_SUM_END && (s&(S4_SLOT_STEP-1))==S4_SLOT_RESIDUE && s%3!=0;
}
#ifdef S4_SHELL_EXC
/* three members in one class 2 or 18 modulo 32, one member 14 modulo 16, no multiple of three */
static int exception_four(u64 a, u64 b, u64 c, u64 d){
    const u64 v[4]={a,b,c,d}; int exceptional=0; u64 class=99;
    for(int i=0;i<4;i++){
        if(v[i]%3==0) return 0;
        if((v[i]&15)==14) exceptional++;
        else if((v[i]&15)==2){ if(class==99) class=v[i]&31; else if(class!=(v[i]&31)) return 0; }
        else return 0;
    }
    return exceptional==1;
}
#else
static int eligible_member(u64 x){ return (x&15)==2 && x%3!=0; }
#endif
#elif defined(S4_MODULAR_SIEVE) && !defined(S4_AUDIT_COUNTERS)
#define S4_USE_MODULAR_SIEVE
#define S4_CHECKPOINT_HEADER "s4ckpt modular1"
#else
#define S4_CHECKPOINT_HEADER "s4ckpt v1"
#endif

static u64 S_lo = 1, S_hi = 10000000ULL;
static int nthreads = 0;               /* 0 = auto: number of online CPUs (sysconf); a positive 3rd argument overrides */
static u64 W = 1ull << 20;
static int opt_noext = 0, opt_verify = 0, opt_resume = 0, opt_test6 = 0;
static long opt_dump4 = 0;
static const char *opt_out = NULL, *opt_ckpt = NULL;
static FILE *out_fp = NULL;
static atomic_int test6_fired = 0;

/* Arithmetic tables for the root sums and differences, all below spf_n.  A read that depends on
   the previous read costs 100-250 ns once a table outgrows the second-level cache, so the
   tables are kept small (3.9 MB at S = 1.2e13, where the former spf/quot/ndivtab took 70 MB)
   and factoring does not walk a table at all. */
static uint8_t *dodd = NULL;        /* dodd[(m-1)/2] = number of divisors of the odd m */
static uint8_t *prime_bits = NULL;  /* bit (m-1)/2 is set when the odd m is prime */
static u64 spf_n = 0;
/* The odd primes p with p*p < spf_n: value, inverse modulo 2^32 and floor((2^32-1)/p).
   An odd p divides the 32-bit m exactly when m*inverse (mod 2^32) is at most the limit,
   and that product is then the quotient.  The arrays are padded to whole blocks of eight
   with entries that divide nothing (inverse 1, limit 0). */
static u32 *small_prime = NULL, *small_inverse = NULL, *small_limit = NULL;
static u32 small_n = 0;
static inline int odd_is_prime(u32 m){ u32 i=(m-1)>>1; return (prime_bits[i>>3]>>(i&7))&1; }
/* number of divisors of any 1 <= m < spf_n */
static inline u32 ndiv(u32 m){ int tz=__builtin_ctz(m); return (u32)(tz+1)*dodd[((m>>tz)-1)>>1]; }
/* The three moduli have 12, 16 and 21 square residues. Give each residue
   its own bit, so one intersection tests both offsets under all three moduli. */
typedef struct { u64 square_bit[65], rejected[65]; } residue_filter;
static residue_filter filter64, filter63, filter65;
static u64 root_bits32[32], root_bits4095[63*65];

#ifdef S4_USE_MODULAR_SIEVE
/* Bit e in row a is set exactly when a+e is a square modulo m.  An empty
   intersection excludes every integer extension, whatever its size.
   The tables are written only at startup, before creating workers. */
#define S4_RESIDUE_WORDS(m) (((m)+63u)/64u)
static u64 fifth25[25*S4_RESIDUE_WORDS(25)], fifth512[512*S4_RESIDUE_WORDS(512)];
static u64 fifth121[121*S4_RESIDUE_WORDS(121)], fifth81[81*S4_RESIDUE_WORDS(81)];
static u64 fifth23[23*S4_RESIDUE_WORDS(23)], fifth31[31*S4_RESIDUE_WORDS(31)];

static void init_fifth_residues(u64 *table, unsigned m){
    unsigned words=S4_RESIDUE_WORDS(m);
    for(unsigned a=0;a<m;a++) for(unsigned r=0;r<m;r++){
        unsigned e=(r*r+m-a)%m;
        table[a*words+e/64] |= 1ull<<(e%64);
    }
}

static inline int common_fifth_residue(const u64 *table, unsigned m, const u64 v[4]){
    unsigned words=S4_RESIDUE_WORDS(m);
    const u64 *a=table+(v[0]%m)*words, *b=table+(v[1]%m)*words;
    const u64 *c=table+(v[2]%m)*words, *d=table+(v[3]%m)*words;
    for(unsigned j=0;j<words;j++) if(a[j]&b[j]&c[j]&d[j]) return 1;
    return 0;
}

static int possible_fifth(const u64 v[4]){
    return common_fifth_residue(fifth25,25,v) && common_fifth_residue(fifth512,512,v)
        && common_fifth_residue(fifth121,121,v) && common_fifth_residue(fifth81,81,v)
        && common_fifth_residue(fifth23,23,v) && common_fifth_residue(fifth31,31,v);
}
#endif

static void init_filter(residue_filter *filter, unsigned modulus, unsigned *next_bit){
    for(unsigned r=0;r<modulus;r++){
        unsigned square = (r*r)%modulus;
        if(!filter->square_bit[square]){
            if(*next_bit >= 64) fatal("too many square residue classes");
            filter->square_bit[square] = 1ull << (*next_bit)++;
        }
    }
    for(unsigned d=0;d<modulus;d++)
        for(unsigned s=0;s<modulus;s++)
            if(!filter->square_bit[(s+d)%modulus])
                filter->rejected[d] |= filter->square_bit[s];
}
static pthread_mutex_t out_mtx = PTHREAD_MUTEX_INITIALIZER;

typedef struct {
    u64 S_done, pairs, S_ge3, triples, sets4, sets5, sets6, ext_cand, ext_sqrt, multi;
    u64 hist5[100];
    u64 region_lo, region_hi;
    double secs;
    char *buf; size_t blen, bcap;  /* per-chunk output buffer */
    long dumped;
    int id;
    u64 max_reps, max_divisors, max_extensions;
} stats_t;

typedef struct {
    u64 next_S0, chunks_done;
    u64 counts[10];  /* on-disk s4ckpt v1 order */
} chunk_snapshot;
static chunk_snapshot *published;
static pthread_mutex_t progress_mtx = PTHREAD_MUTEX_INITIALIZER;

/* The worker owns its live statistics. Publish counters and position
   together, only after the completed chunk's output has been flushed. */
static void publish_progress(const stats_t *st, u64 next, u64 chunks){
    chunk_snapshot snapshot = {next, chunks, {
        st->S_done,st->pairs,st->S_ge3,st->triples,st->sets4,st->sets5,
        st->sets6,st->multi,st->ext_cand,st->ext_sqrt
    }};
    pthread_mutex_lock(&progress_mtx);
    published[st->id]=snapshot;
    pthread_mutex_unlock(&progress_mtx);
}

static double now_sec(void){ struct timespec ts; clock_gettime(CLOCK_MONOTONIC,&ts); return ts.tv_sec + ts.tv_nsec*1e-9; }

static inline u64 isqrt64(u64 n){
    u64 r=(u64)sqrt((double)n); if(r>0xFFFFFFFFull) r=0xFFFFFFFFull;   /* keep r*r and (r+1)^2 free of overflow */
    while(r*r>n) r--;
    while(r<0xFFFFFFFFull && (r+1)*(r+1)<=n) r++;
    return r;
}
static inline u64 isqrt128(u128 n){
    if(n < ((u128)1<<64)) return isqrt64((u64)n);
    u64 r=(u64)sqrtl((long double)n);
    while((u128)r*r>n) r--;
    while((u128)(r+1)*(r+1)<=n) r++;
    return r;
}
static inline int is_sq128(u128 n){ u64 r=isqrt128(n); return (u128)r*r==n; }

static void u128_str(char *buf, u128 v){
    char tmp[48]; int i=0; if(v==0){ strcpy(buf,"0"); return; }
    while(v){ tmp[i++]=(char)('0'+(int)(v%10)); v/=10; }
    int j=0; while(i) buf[j++]=tmp[--i]; buf[j]=0;
}

/* ---------- output buffering / durable alerts ---------- */
static void buf_append(stats_t *st, const char *s){
    size_t n=strlen(s);
    if(st->blen+n+1 > st->bcap){ st->bcap=(st->blen+n+1)*2+65536; st->buf=realloc(st->buf,st->bcap); if(!st->buf){ perror("realloc buf"); exit(1); } }
    memcpy(st->buf+st->blen,s,n); st->blen+=n; st->buf[st->blen]=0;
}
static void flush_buf(stats_t *st){
    if(st->blen==0) return;
    pthread_mutex_lock(&out_mtx);
    if(fwrite(st->buf,1,st->blen,out_fp)!=st->blen || fflush(out_fp)!=0) fatal("result output failed");
    pthread_mutex_unlock(&out_mtx);
    st->blen=0;
}
static void durable_alert(const char *line){
    /* a 6-set (or the --test-sixset drill): write at once, fsync, to results file + SIXSET_FOUND.txt + stderr */
    pthread_mutex_lock(&out_mtx);
    FILE *f=fopen("SIXSET_FOUND.txt","a");
    if(f){ fputs(line,f); fflush(f); fsync(fileno(f)); fclose(f); }
    fputs(line,out_fp); fflush(out_fp); fsync(fileno(out_fp));
    fputs(line,stderr); fflush(stderr);
    pthread_mutex_unlock(&out_mtx);
}


/* ---------- factorisation / divisors ---------- */
typedef struct { u64 p[24]; int e[24]; int n; } fact_t;
static inline void fact_put(fact_t *f, u64 pr, int e){
    int i; for(i=0;i<f->n;i++) if(f->p[i]==pr){ f->e[i]+=e; return; }
    f->p[f->n]=pr; f->e[f->n]=e; f->n++;
}
/* The prime factorisation of the odd m, 1 <= m < spf_n, primes increasing; returns their number.
   Trial division by the small primes, eight per step, stopping as soon as the cofactor is 1 or
   prime (one bitmap read).  A composite cofactor always has a prime factor in the table. */
static inline int factor_odd(u32 m, u32 *primes, int *exponents){
    int count=0;
    if(m==1) return 0;
    if(odd_is_prime(m)){ primes[0]=m; exponents[0]=1; return 1; }
    for(u32 block=0;;block+=8){
        if(block>=small_n) fatal("factor table inconsistency");
#ifdef S4_VECTOR
        __m256i quotient=_mm256_mullo_epi32(_mm256_set1_epi32((int)m),
                                            _mm256_load_si256((const __m256i*)(small_inverse+block)));
        __m256i limit=_mm256_load_si256((const __m256i*)(small_limit+block));
        unsigned divides=(unsigned)_mm256_movemask_ps(_mm256_castsi256_ps(
            _mm256_cmpeq_epi32(_mm256_min_epu32(quotient,limit),quotient)));
#else
        unsigned divides=0;
        for(int lane=0;lane<8;lane++) divides |= (unsigned)(m*small_inverse[block+lane] <= small_limit[block+lane]) << lane;
#endif
        if(!divides) continue;
        do{                                         /* the primes of this block that divide m */
            u32 index=block+(u32)__builtin_ctz(divides); divides&=divides-1;
            u32 inverse=small_inverse[index], bound=small_limit[index];
            int e=1; m*=inverse;
            for(;;){ u32 q=m*inverse; if(q>bound) break; m=q; e++; }
            primes[count]=small_prime[index]; exponents[count]=e; count++;
        }while(divides);
        if(m==1) return count;
        if(odd_is_prime(m)){ primes[count]=m; exponents[count]=1; return count+1; }
    }
}
/* The prime factorisation of x*y for 1 <= x < y < spf_n of equal parity.  Order: 2, the odd
   primes of x increasing, then the new odd primes of y increasing (the order of the former
   table walk; the divisor order of former_order() follows from it). */
static void factor_pair(fact_t *f, u32 x, u32 y){
    u32 xp[16], yp[16]; int xe[16], ye[16];
    int x2=__builtin_ctz(x), y2=__builtin_ctz(y);
    int xn=factor_odd(x>>x2,xp,xe), yn=factor_odd(y>>y2,yp,ye);
    f->n=0;
    if(x2+y2){ f->p[0]=2; f->e[0]=x2+y2; f->n=1; }
    for(int i=0;i<xn;i++){ f->p[f->n]=xp[i]; f->e[f->n]=xe[i]; f->n++; }
    for(int i=0;i<yn;i++) fact_put(f,yp[i],ye[i]);
}
/* ---------- extension of a 4-set ---------- */
/* The candidate roots of one difference D = ra^2 - rb^2: every u with u^2 - w^2 = D, 0 < w < u.
   The arrays hold `capacity` entries, a multiple of four; entries from `count` up to the next
   multiple of four are padding (u = 0, which never exceeds sqrt(A)). */
typedef struct {
    u32 ra, rb;
    int count, capacity;
    double *u;              /* the roots, exact in a double (S4_MAX_S) */
#ifdef S4_AUDIT_COUNTERS
    u64 *bits;              /* square-residue classes of u*u under the three moduli */
#endif
} root_cache_entry;

/* Many triples of representations share two roots. The ordered pair (ra, rb)
   determines the factored difference. */
#define ROOT_CACHE_SIZE 256
static _Thread_local root_cache_entry root_cache[ROOT_CACHE_SIZE];

/* All divisors of the factored number as exact doubles, in mixed-radix order:
   the complementary divisor of out[t] is out[n-1-t]. */
static int gen_divisors(const fact_t *f, double *out){
    int n=1; out[0]=1.0;
    for(int i=0;i<f->n;i++){
        int cur=n; double pk=1.0;
        for(int e=1;e<=f->e[i];e++){
            pk*=(double)f->p[i];
            double *restrict dst=out+n; const double *restrict src=out;
            for(int j=0;j<cur;j++) dst[j]=src[j]*pk;
            n+=cur;
        }
    }
    return n;
}
/* The same in integers and with a bound, for the rare ordering path below. */
static int gen_divisors_u64(const fact_t *f, u64 *out, int max){
    int n=1; out[0]=1;
    for(int i=0;i<f->n;i++){
        int cur=n; u64 pk=1;
        for(int e=1;e<=f->e[i];e++){ pk*=f->p[i]; for(int j=0;j<cur;j++){ if(n>=max) return -1; out[n++]=out[j]*pk; } }
    }
    return n;
}

static root_cache_entry *extension_roots(u32 ra, u32 rb, stats_t *st){
    u32 hash = ra * 2654435761u ^ rb * 2246822519u;
    root_cache_entry *entry = &root_cache[(hash ^ (hash >> 16)) % ROOT_CACHE_SIZE];
    if(entry->ra == ra && entry->rb == rb) return entry;
    fact_t factors; factors.n = 0;
    factor_pair(&factors, ra-rb, ra+rb);
    u64 nd = 1;                                    /* number of divisors of D */
    for(int i=0;i<factors.n;i++){
        nd *= (u64)factors.e[i]+1;
        if(nd > S4_MAX_DIVS) fatal("divisor capacity exceeded");
    }
    if(nd > st->max_divisors) st->max_divisors = nd;
    /* f*g = D with f < g of equal parity gives the root u = (f+g)/2.  For odd D that is every
       pair of complementary divisors.  An even D is a multiple of four (it is a difference of
       two squares) and both factors are even: f = 2f', g = 2g' with f'g' = D/4 and u = f'+g'. */
    /* Regular sums have roots 2 mod 4. Every complementary pair for
       D/16 consists of an odd divisor and its even complement. */
    if(factors.p[0]!=2 || factors.e[0]<5) fatal("invalid homogeneous difference");
    const double even_power=(double)(1ull<<(factors.e[0]-4));
    factors.e[0]=0;
    double divisors[S4_MAX_DIVS < 4 ? 4 : S4_MAX_DIVS];
    int count=gen_divisors(&factors,divisors);
    int need = (count + 3) & ~3;
    if(need > entry->capacity){
        free(entry->u);
#ifdef S4_AUDIT_COUNTERS
        entry->u = aligned_alloc(32, (size_t)need * 2 * sizeof(double));
#else
        entry->u = aligned_alloc(32, (size_t)need * sizeof(double));
#endif
        if(!entry->u) fatal("extension root allocation failed");
#ifdef S4_AUDIT_COUNTERS
        entry->bits = (u64*)(entry->u + need);
#endif
        entry->capacity = need;
    }
    entry->ra = ra;
    entry->rb = rb;
    entry->count = count;
    double *restrict u = entry->u;
    for(int t=0;t<count;t++) u[t] = 2*(divisors[t]+even_power*divisors[count-1-t]);
    for(int t=count; t&3; t++) u[t] = 0.0;
#ifdef S4_AUDIT_COUNTERS
    for(int t=0;t<count;t++){
        u64 root = (u64)u[t];
        entry->bits[t] = root_bits32[root&31] | root_bits4095[root%(63*65)];
    }
    for(int t=count; t&3; t++) entry->bits[t] = ~0ull;
#endif
    return entry;
}

/* Rare path: a 4-set with two or more extensions.  The former engine listed them in the order
   of its divisor enumeration (all divisors f of D in mixed-radix order, kept when f < D/f and
   the parities agree).  Reproduce that order, so result lines stay byte-identical. */
static void former_order(u64 A, u32 ra, u32 rb, u128 *ext, int n){
    fact_t factors; factors.n = 0;
    factor_pair(&factors, ra-rb, ra+rb);
    u64 divisors[S4_MAX_DIVS];
    int nd = gen_divisors_u64(&factors, divisors, S4_MAX_DIVS);
    if(nd<0) fatal("divisor capacity exceeded");
    u128 ordered[S4_MAX_EXT < 2 ? 2 : S4_MAX_EXT]; int m=0;
    for(int t=0;t<nd;t++){
        u64 f = divisors[t], g = divisors[nd-1-t];
        if(f >= g || ((f ^ g) & 1)) continue;
        u64 u = (f+g)>>1;
        u128 usq = (u128)u*u; if(usq <= A) continue;
        u128 e = usq - A;
        for(int s=0;s<n;s++) if(ext[s]==e){ if(m>=n) fatal("extension order reconstruction failed"); ordered[m++]=e; break; }
    }
    if(m!=n) fatal("extension order reconstruction failed");
    memcpy(ext, ordered, (size_t)n*sizeof(u128));
}

/* Is u*u + delta a perfect square?  u >= 0 and delta are integers held exactly in doubles.
   It is one exactly when r = round(sqrt(u*u + delta)) satisfies (r-u)(r+u) = delta.  Below
   S4_MAX_S the rounded root of a square is that root, r-u and r+u are exact, and the fused
   multiply-add returns zero only for an exact zero, so the test has neither false hits nor
   misses.  A negative u*u + delta gives NaN, which compares unequal. */
static inline int square_sum(double u, double delta){
    double r = nearbyint(sqrt(fma(u,u,delta)));
    return fma(r-u,r+u,-delta) == 0.0;
}
#ifdef S4_VECTOR
/* The same for four roots at once; a lane is all ones where u*u + delta is a square. */
static inline __m256d square_sums(__m256d u, __m256d delta){
    __m256d r = _mm256_round_pd(_mm256_sqrt_pd(_mm256_fmadd_pd(u,u,delta)),
                                _MM_FROUND_TO_NEAREST_INT|_MM_FROUND_NO_EXC);
    return _mm256_cmp_pd(_mm256_fmsub_pd(_mm256_sub_pd(r,u),_mm256_add_pd(r,u),delta),
                         _mm256_setzero_pd(),_CMP_EQ_OQ);
}
#endif

/* A root u for which e + C1 is a square, e = u*u - A > 0.  Returns 1 and the extension when
   e + C2 is a square too, 0 when it is not, -1 when e is a member of the 4-set itself. */
static inline int exact_extension(u64 u, u64 A, u64 C1, u64 C2, const u64 *v, u128 *extension){
    u128 e = (u128)u*u - A;
    if(e==v[0]||e==v[1]||e==v[2]||e==v[3]) return -1;
    if(!is_sq128(e + C1) || !is_sq128(e + C2)) return 0;
    *extension = e;
    return 1;
}

/* v[0..3] distinct positive elements, rt[i][j] = sqrt(v[i]+v[j]), est[t] = d(ra-rb)*d(ra+rb) for
   the t-th pair below.  Writes extensions e into out. */
static int extend4(const u64 *v, const u32 rt[4][4], const u32 *est, u128 *out, int maxout, stats_t *st){
    /* pick the pair (i,j) whose difference D = v[i]-v[j] = rt[i][k]^2 - rt[j][k]^2 = (ra-rb)(ra+rb) has the
       fewest divisors, estimated cheaply as d(ra-rb)*d(ra+rb) from a precomputed table; factor only that one */
    static const int pr[6][3] = {{0,1,2},{2,3,0},{0,2,1},{1,3,0},{0,3,1},{1,2,0}};
    u64 best=~0ull; int bi=0,bj=1,bk=2;
    for(int t=0;t<6;t++){
        int i=pr[t][0], j=pr[t][1], k=pr[t][2];
        if(v[i]<v[j]){ int s=i; i=j; j=s; }
        if(est[t]<best){ best=est[t]; bi=i; bj=j; bk=k; }
    }
    int i=bi, j=bj;
    u64 A=v[i];                          /* A > B,  D = A-B */
    const root_cache_entry *entry = extension_roots(rt[i][bk], rt[j][bk], st);
    int o1=-1,o2=-1; for(int t=0;t<4;t++) if(t!=i && t!=j){ if(o1<0) o1=t; else o2=t; }
    u64 C1=v[o1], C2=v[o2];
    int cnt=0;
    st->ext_cand += entry->count;
    /* e = u*u - A is positive exactly when u exceeds floor(sqrt(A)). */
    const double root_A = (double)isqrt64(A);
    /* e + C1 = u*u + delta. */
    const double delta = (double)((i64)C1 - (i64)A);
    /* The root with e = C2 is in every list and always passes the test of e + C1,
       because C2 + C1 is a square.  The loop leaves it out. */
    const double same_2 = rt[i][o2];
    u64 reached = 0;                     /* roots that reached the exact tests */
#ifdef S4_AUDIT_COUNTERS
    /* Count what the former loop passed to its square tests: residue filter passed, e > 0,
       e not a member.  e repeats v[m] exactly when u*u = A + v[m]: a known root, or sqrt(2A). */
    u64 former_tested = 0;
    i64 d1 = (i64)C1 - (i64)A, d2 = (i64)C2 - (i64)A;
    u64 a1_64=(u64)((d1%64+64)%64), a2_64=(u64)((d2%64+64)%64);
    u64 a1_63=(u64)((d1%63+63)%63), a2_63=(u64)((d2%63+63)%63);
    u64 a1_65=(u64)((d1%65+65)%65), a2_65=(u64)((d2%65+65)%65);
    u64 rejected = filter64.rejected[a1_64] | filter64.rejected[a2_64]
                 | filter63.rejected[a1_63] | filter63.rejected[a2_63]
                 | filter65.rejected[a1_65] | filter65.rejected[a2_65];
    const u64 twice = isqrt64(2*A);
    const double same_i = twice*twice==2*A ? (double)twice : -1.0;
    const double same_j = rt[i][j], same_1 = rt[i][o1];
#endif
#define S4_TRY_ROOT(root) do{ \
        u128 e_; int verdict_ = exact_extension((u64)(root),A,C1,C2,v,&e_); \
        reached += verdict_>=0; \
        if(verdict_>0){ if(cnt>=maxout) fatal("extension capacity exceeded"); out[cnt]=e_; cnt++; } \
    }while(0)
#ifdef S4_VECTOR
    const __m256d v_root_A = _mm256_set1_pd(root_A), v_delta = _mm256_set1_pd(delta);
    const __m256d v_same_2 = _mm256_set1_pd(same_2);
#ifdef S4_AUDIT_COUNTERS
    const __m256d v_same_i = _mm256_set1_pd(same_i), v_same_j = _mm256_set1_pd(same_j);
    const __m256d v_same_1 = _mm256_set1_pd(same_1);
    const __m256i v_rejected = _mm256_set1_epi64x((long long)rejected);
#endif
    for(int t=0;t<entry->count;t+=4){
        __m256d u = _mm256_load_pd(entry->u+t);
        __m256d positive = _mm256_cmp_pd(u,v_root_A,_CMP_GT_OQ);
        __m256d is_same_2 = _mm256_cmp_pd(u,v_same_2,_CMP_EQ_OQ);
        __m256d hit = _mm256_and_pd(square_sums(u,v_delta),positive);
        unsigned mask = (unsigned)_mm256_movemask_pd(_mm256_andnot_pd(is_same_2,hit));
#ifdef S4_AUDIT_COUNTERS
        __m256i bits = _mm256_load_si256((const __m256i*)(entry->bits+t));
        __m256d pass = _mm256_castsi256_pd(_mm256_cmpeq_epi64(_mm256_and_si256(bits,v_rejected),_mm256_setzero_si256()));
        __m256d same = _mm256_or_pd(
            _mm256_or_pd(_mm256_cmp_pd(u,v_same_i,_CMP_EQ_OQ),_mm256_cmp_pd(u,v_same_j,_CMP_EQ_OQ)),
            _mm256_or_pd(_mm256_cmp_pd(u,v_same_1,_CMP_EQ_OQ),is_same_2));
        former_tested += (unsigned)__builtin_popcount((unsigned)_mm256_movemask_pd(
            _mm256_andnot_pd(same,_mm256_and_pd(pass,positive))));
#endif
        while(mask){
            int lane = __builtin_ctz(mask); mask &= mask-1;
            S4_TRY_ROOT(entry->u[t+lane]);
        }
    }
#else
    for(int t=0;t<entry->count;t++){
        double u = entry->u[t];
#ifdef S4_AUDIT_COUNTERS
        former_tested += !(entry->bits[t] & rejected) && u > root_A
                         && u!=same_i && u!=same_j && u!=same_1 && u!=same_2;
#endif
        if(square_sum(u,delta) && u > root_A && u != same_2) S4_TRY_ROOT(u);
    }
#endif
#undef S4_TRY_ROOT
#ifdef S4_AUDIT_COUNTERS
    (void)reached;
    st->ext_sqrt += former_tested;
#else
    st->ext_sqrt += reached;
#endif
    if(cnt>=2) former_order(A, rt[i][bk], rt[j][bk], out, cnt);
    if((u64)cnt>st->max_extensions) st->max_extensions=(u64)cnt;
    return cnt;
}

static int verify_set(const u128 *x, int n){
    for(int i=0;i<n;i++) for(int j=i+1;j<n;j++){ if(x[i]==x[j]) return 0; if(!is_sq128(x[i]+x[j])) return 0; }
    return 1;
}
/* sort descending and format "tag [a,b,...] S=... [verify note]\n" */
static void format_set(char *dst, size_t cap, const char *tag, u128 *x, int n, u64 S){
    for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) if(x[j]>x[i]){ u128 t=x[i]; x[i]=x[j]; x[j]=t; }
    char num[48]; size_t len=0;
    len+=(size_t)snprintf(dst+len,cap-len,"%s [",tag);
    for(int i=0;i<n;i++){ u128_str(num,x[i]); len+=(size_t)snprintf(dst+len,cap-len,"%s%s",num,i<n-1?",":""); }
    snprintf(dst+len,cap-len,"] S=%llu%s\n",(unsigned long long)S, verify_set(x,n)?"":"  *** VERIFY FAILED ***");
}

/* ---------- worker ---------- */
typedef struct {
    u32 *qnext; uint8_t *inited; uint16_t *cnt; u32 *off; u32 *pv; u64 pvcap;
    u32 *hit_at, *hit_p; u64 hitcap;   /* the representations of the current chunk: S-S0 and p */
    u32 *est_qq, *est_qp;          /* divisor-count estimates of the current S, see fill_estimates() */
} work_t;

/* The six differences of a 4-set built from the representations x < y < z of S are differences
   of two squares of roots of S: q_i^2 - q_j^2 or q_i^2 - p_j^2 with i < j among x, y, z.  The
   estimate d(ra-rb)*d(ra+rb) of the number of divisors therefore depends on the two
   representations only, and one table per S serves all its 4-sets.  The table reads of one S
   run back to back here, so their memory latencies overlap. */
static void fill_estimates(work_t *w, const u64 *pl, const u64 *ql, unsigned k){
    for(unsigned i=0;i<k;i++) for(unsigned j=i+1;j<k;j++){
        u32 qi=(u32)ql[i], qj=(u32)ql[j], pj=(u32)pl[j];
        w->est_qq[i*k+j] = ndiv(qi-qj)*ndiv(qi+qj);
        w->est_qp[i*k+j] = ndiv(qi-pj)*ndiv(qi+pj);
    }
}

static void handle_4set(u64 S, i64 a, i64 b, i64 c, i64 d, u32 r_ab, u32 r_ac, u32 r_ad, u32 r_bc, u32 r_bd, u32 r_cd, const u32 *est, stats_t *st){
    u64 v[4] = {(u64)a,(u64)b,(u64)c,(u64)d};
    u32 rt[4][4] = {{0,r_ab,r_ac,r_ad},{r_ab,0,r_bc,r_bd},{r_ac,r_bc,0,r_cd},{r_ad,r_bd,r_cd,0}};
    char line[4096];
    if(opt_verify){
        for(int i=0;i<4;i++) for(int j=i+1;j<4;j++) if((u64)rt[i][j]*rt[i][j] != v[i]+v[j] || v[i]==v[j]){
            snprintf(line,sizeof line,"BAD 4-set S=%llu [%lld,%lld,%lld,%lld]\n",(unsigned long long)S,(long long)a,(long long)b,(long long)c,(long long)d);
            buf_append(st,line); flush_buf(st); fatal("quadruple verification failed"); }
    }
    st->sets4++;
    /* NOTE: a 4-set with all elements divisible by k^2 may still extend to a PRIMITIVE 5-set
       (the odd-one-out families, e.g. residues (0,0,0,0,1) mod 4), so non-primitive 4-sets cannot be skipped. */
    if(opt_dump4 && st->dumped < opt_dump4){
        st->dumped++;
        snprintf(line,sizeof line,"4: [%lld,%lld,%lld,%lld] S=%llu\n",(long long)a,(long long)b,(long long)c,(long long)d,(unsigned long long)S);
        buf_append(st,line);
    }
    if(opt_noext) return;
#ifdef S4_USE_MODULAR_SIEVE
    if(!possible_fifth(v)) return;
#endif
    u128 ext[S4_MAX_EXT < 2 ? 2 : S4_MAX_EXT];   /* two at least: the drill below reads ext[1] */
    int ne = extend4(v, rt, est, ext, S4_MAX_EXT, st);
    if(ne==0) return;
    u64 vmax = v[0]; for(int i=1;i<4;i++) if(v[i]>vmax) vmax=v[i];
#ifdef S4_CAPPED
    /* Shell: keep every homogeneous fifth up to the cap, below, between or above the base.
       A five is then reported once for each of its admissible bases. */
    int kept=0;
#ifdef S4_SHELL_EXC
    const u64 regular_class=((v[0]&15)==14 ? v[1] : v[0])&31;
#else
    const u64 regular_class=v[0]&31;
#endif
    for(int t=0;t<ne;t++)
        if(ext[t]<=BASE_MAX && (ext[t]&31)==regular_class && ext[t]%3!=0)
            ext[kept++]=ext[t];
    ne=kept;
    vmax=0;
#endif
    if(ne>=2){
        /* a 4-set lying in >=2 different 5-sets: the raw material for a 6-set */
        st->multi++;
        char num[48]; size_t len=0;
        len+=(size_t)snprintf(line+len,sizeof line-len,"M: [%llu,%llu,%llu,%llu] ext=[",(unsigned long long)v[0],(unsigned long long)v[1],(unsigned long long)v[2],(unsigned long long)v[3]);
        for(int t=0;t<ne && len<sizeof line-64;t++){ u128_str(num,ext[t]); len+=(size_t)snprintf(line+len,sizeof line-len,"%s%s",num,t<ne-1?",":""); }
        snprintf(line+len,sizeof line-len,"] S=%llu\n",(unsigned long long)S);
        buf_append(st,line);
        if(opt_test6 && !atomic_exchange_explicit(&test6_fired,1,memory_order_relaxed)){
            u128 x[6]={v[0],v[1],v[2],v[3],ext[0],ext[1]};
            format_set(line,sizeof line,"TEST-6SET (NOT A SOLUTION, --test-sixset drill):",x,6,S);
            durable_alert(line);
        }
    }
    for(int t=0;t<ne;t++){
        if(ext[t] > vmax){
            st->sets5++;
            int lg=0; u128 e=ext[t]; while(e>1){ e>>=1; lg++; } if(lg>99) lg=99; st->hist5[lg]++;
            u128 x[5]={v[0],v[1],v[2],v[3],ext[t]};
            format_set(line,sizeof line,"5:",x,5,S); buf_append(st,line);
        }
    }
    for(int t=0;t<ne;t++) for(int s=t+1;s<ne;s++){
        if(is_sq128(ext[t]+ext[s])){
            st->sets6++;
            u128 x[6]={v[0],v[1],v[2],v[3],ext[t],ext[s]};
            format_set(line,sizeof line,"!!!!!!!! FOUND 6-SET:",x,6,S);
            durable_alert(line);
        }
    }
}

static void grow_hits(work_t *w){
    w->hitcap += w->hitcap/4 + 4096;
    w->hit_at = realloc(w->hit_at, w->hitcap*sizeof(u32));
    w->hit_p = realloc(w->hit_p, w->hitcap*sizeof(u32));
    if(!w->hit_at||!w->hit_p){ perror("realloc"); exit(1); }
}

static void process_chunk(u64 S0, u64 S1, work_t *w, stats_t *st){
    st->S_done+=S1-S0;
#ifdef S4_REGULAR_PACKED
    const u64 first_sum=S0+((S4_SLOT_RESIDUE-S0)&(S4_SLOT_STEP-1));
    if(first_sum>=S1) return;
    const u64 n=1+(S1-1-first_sum)/S4_SLOT_STEP;
#else
    const u64 n=S1-S0;
#endif
    u64 pmax = isqrt64((S1-1)/2);
    memset(w->cnt, 0, n*sizeof(uint16_t));
    /* pass 1: count, and note every representation in the order found (p rising, then S rising) */
    u64 hits=0;
    const u64 qmax=isqrt64(SQUARE_CAP);
    const u64 first_p=S0>SQUARE_CAP ? isqrt64(S0-SQUARE_CAP-1)+1 : 1;
    /* An anchor has q*q = u3+u4 > E+G, that is q > qa (and p not a multiple of three under the
       mod-3 rule).  A cross pair has p*p > E, that is p > pb. */
    const u64 qa=isqrt64((u64)S4_BAND_LO+(u64)S4_TOP_LO), pb=isqrt64((u64)S4_BAND_LO);
    /* Anchors of this chunk have p*p <= S1-1-(qa+1)^2; cross pairs have pb < p <= pmax. */
    u64 range_lo[2], range_hi[2]; int ranges=0;
    {
        u64 a_hi=0; int have_a=0;
        if(S1-1 >= (qa+1)*(qa+1)){ a_hi=isqrt64(S1-1-(qa+1)*(qa+1)); if(a_hi>pmax) a_hi=pmax; have_a = a_hi>=first_p; }
        u64 b_lo = pb+1>first_p ? pb+1 : first_p;
        if(have_a && a_hi+1>=b_lo){ range_lo[0]=first_p; range_hi[0]=pmax; ranges = pmax>=first_p; }
        else{
            if(have_a){ range_lo[ranges]=first_p; range_hi[ranges]=a_hi; ranges++; }
            if(b_lo<=pmax){ range_lo[ranges]=b_lo; range_hi[ranges]=pmax; ranges++; }
        }
    }
    for(int range=0;range<ranges;range++)
#ifdef S4_SHELL_EXC
    for(u64 p=range_lo[range]+(range_lo[range]&1);p<=range_hi[range];p+=2){
        const u64 q_class = (p&3)==2 ? 0 : 2;      /* one root of each kind */
#else
    for(u64 p=range_lo[range]+((2-range_lo[range])&3);p<=range_hi[range];p+=4){
        const u64 q_class = 2;
#endif
        /* A root that was left out of some earlier chunks holds a stale start: its sum lies
           below this chunk.  The first q of this chunk is then computed afresh. */
        if(!w->inited[p] || p*p+(u64)w->qnext[p]*w->qnext[p]<S0){
            u64 q=p;
            if(S0 > 2*p*p){ q = isqrt64(S0 - p*p); if(q*q < S0 - p*p) q++; }
            q+=(q_class-q)&3;
            w->qnext[p]=(u32)q; w->inited[p]=1;
        }
        u64 q=w->qnext[p];
        u64 S=p*p+q*q;
        while(S<S1){
            if(q>qmax) break;
            if(eligible_sum(S) && ((q>qa && (!S4_SHELL_MOD3 || p%3!=0)) || p>pb)){
#ifdef S4_REGULAR_PACKED
            const u64 slot=(S-first_sum)/S4_SLOT_STEP;
#else
            const u64 slot=S-S0;
#endif
            if(w->cnt[slot]==UINT16_MAX) fatal("representation counter overflow");
            if(hits==w->hitcap) grow_hits(w);
            w->cnt[slot]++; w->hit_at[hits]=(u32)slot; w->hit_p[hits]=(u32)p; hits++;
#ifdef S4_CAPPED
            }
#endif
#ifdef S4_REGULAR_PACKED
            S+=8*q+16; q+=4;
#else
            S+=2*q+1; q++;
#endif
        }
        w->qnext[p]=(u32)q;
    }
    /* pass 2: offsets */
    u64 T=0; for(u64 i=0;i<n;i++){
        w->off[i]=(u32)T; T+=w->cnt[i];
        if(T>UINT32_MAX) fatal("representation offset overflow");
    }
    if(T!=hits) fatal("representation count mismatch");
    st->pairs += T;
    if(T > w->pvcap){ w->pvcap = T + T/4 + 1024; w->pv = realloc(w->pv, w->pvcap*sizeof(u32)); if(!w->pv){ perror("realloc"); exit(1);} }
    /* pass 3: fill, replaying pass 1 (the former second sweep over all p found the same
       representations in the same order) */
    for(u64 h=0;h<hits;h++) w->pv[w->off[w->hit_at[h]]++]=w->hit_p[h];
    /* pass 4: process S with >=3 representations */
    u64 pl[S4_MAX_REPS], ql[S4_MAX_REPS], P[S4_MAX_REPS], Q[S4_MAX_REPS];
    for(u64 i=0;i<n;i++){
        unsigned k=w->cnt[i];
        if(k>st->max_reps) st->max_reps=k;
        if(k<3) continue;
#ifdef S4_REGULAR_PACKED
        u64 S=first_sum+S4_SLOT_STEP*i;
#else
        u64 S=S0+i;
#endif
        if((S&3)==2) continue;                 /* 4-subsets of 5-/6-sets never have S = 2 mod 4 */
        st->S_ge3++;
        u64 start = i? w->off[i-1] : 0;
        if(k>S4_MAX_REPS) fatal("representation capacity exceeded");
        for(unsigned t=0;t<k;t++){ u64 p=w->pv[start+t]; pl[t]=p; P[t]=p*p; Q[t]=S-P[t]; ql[t]=isqrt64(Q[t]); }

        int est_ready = 0;                      /* the estimate tables of this S are filled at its first 4-set */
        st->triples += (u64)k*(k-1)*(k-2)/6;
        /* P is increasing and Q decreasing.  In both reconstructions a > b > c > d with
           a+b = Q[x], c+d = P[x], a+c = Q[y], b+d = P[y] and {a+d, b+c} = {P[z], Q[z]}.
           The shell needs b > E: the anchor x has Q[x] > 2E and y, z have P > E. */
        for(unsigned x=0;x+2<k;x++){
          if(Q[x]<=(u64)S4_BAND_LO+(u64)S4_TOP_LO) break;
          if(S4_SHELL_MOD3 && pl[x]%3==0) continue;
          for(unsigned y=x+1;y+1<k;y++){
            if(P[y]<=(u64)S4_BAND_LO) continue;
            for(unsigned z=y+1;z<k;++z){
              /* Twice the smallest member is P[x]+P[y]-P[z] or P[x]+P[y]-Q[z]. */
              if(P[z]>=P[x]+P[y]) break;
              for(int cls=0;cls<2;cls++){
                if(cls && Q[z]==P[z]) continue;
                i64 x1=(i64)Q[x], x2=(i64)Q[y], x3 = cls==0 ? (i64)Q[z] : (i64)P[z];
                i64 SS=(i64)S;
                i64 a=(x1+x2+x3-SS)/2, b=(x1-x2-x3+SS)/2, c=(-x1+x2-x3+SS)/2, d=(-x1-x2+x3+SS)/2;
                if(a<=0||b<=0||c<=0||d<=0) continue;
#ifdef S4_SHELL_EXC
                if((u64)a>BASE_MAX || !exception_four((u64)a,(u64)b,(u64)c,(u64)d)) continue;
#else
                if((u64)a>BASE_MAX || !eligible_member(a) || !eligible_member(b) ||
                   !eligible_member(c) || !eligible_member(d)) continue;
#endif
                if(b<=S4_BAND_LO || a<=S4_TOP_LO) continue;
                u32 r_ab=(u32)ql[x], r_ac=(u32)ql[y], r_cd=(u32)pl[x], r_bd=(u32)pl[y];
                u32 r_ad = cls==0 ? (u32)ql[z] : (u32)pl[z];
                u32 r_bc = cls==0 ? (u32)pl[z] : (u32)ql[z];
                u32 est[6]={0,0,0,0,0,0};
                if(!opt_noext){
                    if(!est_ready){ fill_estimates(w,pl,ql,k); est_ready=1; }
                    const u32 *qq=w->est_qq, *qp=w->est_qp;
                    /* in the order of the pair table of extend4: (a,b) (c,d) (a,c) (b,d) (a,d) (b,c) */
                    est[0] = cls==0 ? qp[y*k+z] : qq[y*k+z];
                    est[1] = cls==0 ? qq[y*k+z] : qp[y*k+z];
                    est[2] = cls==0 ? qp[x*k+z] : qq[x*k+z];
                    est[3] = cls==0 ? qq[x*k+z] : qp[x*k+z];
                    est[4] = qp[x*k+y];
                    est[5] = qq[x*k+y];
#ifdef S4_SHELL_EXC
                    {   /* the fifth is found from a difference of two regular members */
                        const i64 member[4]={a,b,c,d};
                        static const int pair[6][2]={{0,1},{2,3},{0,2},{1,3},{0,3},{1,2}};
                        for(int t=0;t<6;t++)
                            if((member[pair[t][0]]&15)==14 || (member[pair[t][1]]&15)==14) est[t]=UINT32_MAX;
                    }
#endif
                }
                handle_4set(S,a,b,c,d,r_ab,r_ac,r_ad,r_bc,r_bd,r_cd,est,st);
              }
            }
          }
        }
    }
}

static void *worker(void *arg){
    stats_t *st=(stats_t*)arg;
    double t0=now_sec();
    u64 pmax_all = isqrt64((S_hi-1)/2)+2;
    work_t w; memset(&w,0,sizeof w);
    w.qnext=calloc(pmax_all+2,sizeof(u32)); w.inited=calloc(pmax_all+2,1);
#ifdef S4_REGULAR_PACKED
    const u64 slots=(W+S4_SLOT_STEP-1)/S4_SLOT_STEP;
#else
    const u64 slots=W;
#endif
    w.hitcap = slots/2+4096; w.hit_at=malloc(w.hitcap*sizeof(u32)); w.hit_p=malloc(w.hitcap*sizeof(u32));
    w.cnt=malloc(slots*sizeof(uint16_t)); w.off=malloc((slots+1)*sizeof(u32));
    w.pvcap = slots/2+4096; w.pv=malloc(w.pvcap*sizeof(u32));
    w.est_qq=malloc((size_t)S4_MAX_REPS*S4_MAX_REPS*2*sizeof(u32));
    if(!w.qnext||!w.inited||!w.cnt||!w.off||!w.pv||!w.est_qq||!w.hit_at||!w.hit_p){ perror("malloc"); exit(1); }
    w.est_qp=w.est_qq+(size_t)S4_MAX_REPS*S4_MAX_REPS;
    u64 completed_chunks=0;
    for(u64 S0=st->region_lo; S0<st->region_hi; S0+=W){
#ifdef S4_CAPPED
        if(stop_at && time(NULL)>=stop_at) break;
#endif
        u64 S1 = S0+W; if(S1>st->region_hi) S1=st->region_hi;
        process_chunk(S0,S1,&w,st);
        flush_buf(st);              /* results of this chunk reach the kernel before the chunk counts as done */
        publish_progress(st,S1,++completed_chunks);
    }
    st->secs=now_sec()-t0;
    free(w.qnext); free(w.inited); free(w.cnt); free(w.off); free(w.pv); free(w.est_qq); free(w.hit_at); free(w.hit_p);
    for(int i=0;i<ROOT_CACHE_SIZE;i++) free(root_cache[i].u);
    return NULL;
}

/* ---------- checkpointing ---------- */
static void write_ckpt(stats_t *st, int done_all){
    if(!opt_ckpt) return;
    chunk_snapshot *snap=malloc(nthreads*sizeof(*snap));
    if(!snap) fatal("checkpoint snapshot allocation failed");
    pthread_mutex_lock(&progress_mtx);
    memcpy(snap,published,nthreads*sizeof(*snap));
    pthread_mutex_unlock(&progress_mtx);
    pthread_mutex_lock(&out_mtx);
    if(fflush(out_fp) || (fsync(fileno(out_fp))!=0 && opt_out)) fatal("could not sync checkpoint results");
    pthread_mutex_unlock(&out_mtx);
    char tmp[4200]; snprintf(tmp,sizeof tmp,"%s.tmp",opt_ckpt);
    FILE *f=fopen(tmp,"w"); if(!f) fatal("could not open temporary checkpoint");
    fprintf(f,S4_CHECKPOINT_HEADER "\n%llu %llu %d %llu\n",(unsigned long long)S_lo,(unsigned long long)S_hi,nthreads,(unsigned long long)W);
    for(int t=0;t<nthreads;t++){
        fprintf(f,"%d %llu %llu",t,(unsigned long long)snap[t].next_S0,(unsigned long long)st[t].region_hi);
        for(int c=0;c<10;c++) fprintf(f," %llu",(unsigned long long)snap[t].counts[c]);
        fputc('\n',f);
    }
    if(done_all) fprintf(f,"DONE\n");
    if(ferror(f) || fflush(f) || fsync(fileno(f)) || fclose(f) || rename(tmp,opt_ckpt))
        fatal("could not publish checkpoint");
    free(snap);
}
static void check_ckpt_header(FILE *f){
    char hdr[64];
    if(!fgets(hdr,sizeof hdr,f)) hdr[0]='\0';
    hdr[strcspn(hdr,"\r\n")]='\0';
    if(strcmp(hdr,S4_CHECKPOINT_HEADER)){
        fprintf(stderr,"checkpoint %s: expected %s\n",opt_ckpt,S4_CHECKPOINT_HEADER); exit(1); }
}
/* thread count recorded in an existing checkpoint (regions depend on it), or -1 */
static int ckpt_thread_count(void){
    FILE *f=fopen(opt_ckpt,"r"); if(!f) return -1;
    unsigned long long a,b,d; int c=-1;
    check_ckpt_header(f);
    if(fscanf(f,"%llu %llu %d %llu",&a,&b,&c,&d)!=4) c=-1;
    fclose(f); return c;
}
/* returns 0 = no checkpoint, 1 = positions restored, 2 = range already complete */
static int read_ckpt(stats_t *st){
    FILE *f=fopen(opt_ckpt,"r"); if(!f) return 0;
    check_ckpt_header(f);
    unsigned long long a=0,b=0,d=0; int c=0;
    if(fscanf(f,"%llu %llu %d %llu\n",&a,&b,&c,&d)!=4 || a!=S_lo || b!=S_hi || c!=nthreads || d!=W){
        fprintf(stderr,"checkpoint %s was written for S_lo=%llu S_hi=%llu threads=%d chunk=%llu; current parameters differ\n",opt_ckpt,a,b,c,d); exit(1); }
    for(int t=0;t<nthreads;t++){
        int id; unsigned long long ns,rh,v[10];
        if(fscanf(f,"%d %llu %llu %llu %llu %llu %llu %llu %llu %llu %llu %llu %llu\n",&id,&ns,&rh,&v[0],&v[1],&v[2],&v[3],&v[4],&v[5],&v[6],&v[7],&v[8],&v[9])!=13
           || id!=t || rh!=st[t].region_hi){ fprintf(stderr,"checkpoint %s: bad line for thread %d\n",opt_ckpt,t); exit(1); }
        if(ns<st[t].region_lo || ns>rh || v[0]!=ns-st[t].region_lo ||
           (ns!=rh && v[0]%W!=0)) fatal("invalid checkpoint cursor or coverage count");
        st[t].region_lo = ns;
        st[t].S_done=v[0]; st[t].pairs=v[1]; st[t].S_ge3=v[2]; st[t].triples=v[3]; st[t].sets4=v[4]; st[t].sets5=v[5];
        st[t].sets6=v[6]; st[t].multi=v[7]; st[t].ext_cand=v[8]; st[t].ext_sqrt=v[9];
    }
    char tail[16]; int done = fgets(tail,sizeof tail,f)!=NULL;
    if(done){
        if(strcmp(tail,"DONE\n") || fgetc(f)!=EOF) fatal("invalid checkpoint trailer");
        for(int t=0;t<nthreads;t++)
            if(st[t].region_lo!=st[t].region_hi) fatal("partial checkpoint marked DONE");
    }
    fclose(f);
    return done?2:1;
}

int main(int argc, char **argv){
    int pos=0;
    for(int i=1;i<argc;i++){
        if(!strcmp(argv[i],"--noext")) opt_noext=1;
        else if(!strcmp(argv[i],"--verify")) opt_verify=1;
        else if(!strcmp(argv[i],"--resume")) opt_resume=1;
#ifdef S4_CAPPED
        else if(!strcmp(argv[i],"--stop-at")){
            if(++i>=argc) fatal("missing UTC deadline in epoch seconds");
            char *end=NULL;
            stop_at=(time_t)strtoll(argv[i],&end,10);
            if(*end || stop_at<=0) fatal("invalid deadline");
        }
#endif
        else if(!strcmp(argv[i],"--test-sixset")) opt_test6=1;
        else if(!strcmp(argv[i],"--dump4") && i+1<argc) opt_dump4=atol(argv[++i]);
        else if(!strcmp(argv[i],"--out") && i+1<argc) opt_out=argv[++i];
        else if(!strcmp(argv[i],"--ckpt") && i+1<argc) opt_ckpt=argv[++i];
        else { pos++; if(pos==1) S_lo=strtoull(argv[i],0,10); else if(pos==2) S_hi=strtoull(argv[i],0,10);
               else if(pos==3) nthreads=atoi(argv[i]); else if(pos==4) W=1ull<<atoi(argv[i]); }
    }
    if(S_lo<1) S_lo=1;
#ifdef S4_CAPPED
    if(S_hi<=S_lo || (opt_ckpt && (opt_noext || opt_test6 || !opt_out)))
        fatal("capped checkpoint requires a nonempty interval, full extensions and a results file");
    if(opt_resume && opt_ckpt && access(opt_ckpt,F_OK)==0 && access(opt_out,F_OK)!=0)
        fatal("missing capped checkpoint results");
#endif
    if(nthreads<=0){                                   /* auto-detect; a resumed checkpoint dictates its own count */
        long n=sysconf(_SC_NPROCESSORS_ONLN); nthreads = n>0 ? (int)n : 1;
        if(opt_ckpt && opt_resume){ int c=ckpt_thread_count(); if(c>0) nthreads=c; }
    }
    if(opt_ckpt && !opt_resume && access(opt_ckpt,F_OK)==0){
        fprintf(stderr,"checkpoint %s exists: add --resume to continue it, or delete it to start over\n",opt_ckpt); return 1; }
    if(opt_out){ out_fp=fopen(opt_out,"a"); if(!out_fp){ perror(opt_out); return 1; } } else out_fp=stdout;

    unsigned next_bit = 0;
#ifdef S4_USE_MODULAR_SIEVE
    init_fifth_residues(fifth25,25); init_fifth_residues(fifth512,512);
    init_fifth_residues(fifth121,121); init_fifth_residues(fifth81,81);
    init_fifth_residues(fifth23,23); init_fifth_residues(fifth31,31);
#endif
    init_filter(&filter64, 64, &next_bit);
    init_filter(&filter63, 63, &next_bit);
    init_filter(&filter65, 65, &next_bit);
    for(unsigned r=0;r<32;r++) root_bits32[r]=filter64.square_bit[(r*r)&63];
    for(unsigned r=0;r<63*65;r++)
        root_bits4095[r]=filter63.square_bit[(r*r)%63] | filter65.square_bit[(r*r)%65];
    /* smallest-prime-factor table up to 2*sqrt(S_hi)+64 (root sums) */
    if(S_hi > S4_MAX_S) fatal("S_hi above 2^49 is not supported by this build");
    spf_n = 2*isqrt64(S_hi)+64;
    u64 odd_n = (spf_n+1)/2;                               /* odd m < spf_n */
    /* spf_code[(m-1)/2] = 1 + index of the smallest prime factor of the odd m, or 0 when m is
       prime or 1.  Only needed to build the tables below. */
    uint16_t *spf_code = calloc(odd_n,sizeof(uint16_t)); if(!spf_code){ perror("calloc spf_code"); return 1; }
    size_t small_max = ((size_t)isqrt64(spf_n)/2+2+15) & ~(size_t)7;   /* odd i with i*i < spf_n, plus padding, in whole blocks */
    small_prime = aligned_alloc(32,small_max*sizeof(u32)); small_inverse = aligned_alloc(32,small_max*sizeof(u32));
    small_limit = aligned_alloc(32,small_max*sizeof(u32));
    if(!small_prime||!small_inverse||!small_limit){ perror("small prime tables"); return 1; }
    for(size_t i=0;i<small_max;i++){ small_prime[i]=0; small_inverse[i]=1; small_limit[i]=0; }
    for(u64 i=3;i*i<spf_n;i+=2) if(!spf_code[(i-1)>>1]){   /* i is prime: all smaller primes have marked their multiples */
        u32 inverse=(u32)i;                                /* correct to 3 bits; each step doubles the precision */
        for(int step=0;step<4;step++) inverse*=2u-(u32)i*inverse;
        small_prime[small_n]=(u32)i; small_inverse[small_n]=inverse; small_limit[small_n]=UINT32_MAX/(u32)i;
        small_n++;
        if(small_n>=UINT16_MAX) fatal("too many small primes for the factor table");
        for(u64 j=i*i;j<spf_n;j+=2*i) if(!spf_code[(j-1)>>1]) spf_code[(j-1)>>1]=(uint16_t)small_n;
    }
    dodd = malloc(odd_n); prime_bits = calloc(odd_n/8+1,1);
    if(!dodd||!prime_bits){ perror("malloc divisor tables"); return 1; }
    dodd[0]=1;
    for(u64 m=3;m<spf_n;m+=2){
        unsigned code=spf_code[(m-1)>>1];
        unsigned count=2;                                  /* m prime */
        if(code){
            /* If m=p^a*r, d(m)=(a+1)d(r). With q=m/p this is
               2*d(q)-d(q/p) for a>=2 and simply 2*d(q) for a=1. */
            u64 p=small_prime[code-1], q=m/p;
            count=2u*dodd[(q-1)>>1] - (q%p==0 ? dodd[(q/p-1)>>1] : 0);
        } else prime_bits[((m-1)>>1)>>3] |= (uint8_t)(1u<<(((m-1)>>1)&7));
        if(count>UINT8_MAX) fatal("divisor-count table overflow");
        dodd[(m-1)>>1]=(uint8_t)count;
    }
    free(spf_code);

    stats_t *st=calloc(nthreads,sizeof(stats_t));
    pthread_t *th=malloc(nthreads*sizeof(pthread_t));
    published=calloc(nthreads,sizeof(*published));
    if(!th || !st || !published) fatal("worker state allocation failed");
    u64 total=S_hi-S_lo;
    for(int t=0;t<nthreads;t++){
        st[t].id=t;
        st[t].region_lo = S_lo + (u64)((u128)total*t/nthreads);
        st[t].region_hi = S_lo + (u64)((u128)total*(t+1)/nthreads);
    }
    int rs = (opt_ckpt && opt_resume) ? read_ckpt(st) : 0;
    if(rs==2){ fprintf(stderr,"checkpoint %s marks S in [%llu, %llu) as complete; nothing to do\n",opt_ckpt,(unsigned long long)S_lo,(unsigned long long)S_hi); return 0; }
    fprintf(stderr,"s4: S in [%llu, %llu), %d threads, chunk %llu, ext=%s%s%s\n",(unsigned long long)S_lo,(unsigned long long)S_hi,nthreads,(unsigned long long)W,opt_noext?"off":"on",
        opt_ckpt?", checkpointing":"", rs==1?", RESUMED from checkpoint":"");
#ifdef S4_AUDIT_COUNTERS
    fprintf(stderr,"s4: ext_sqrt counts the roots that pass the residue filter of the engine of 2026-11-29\n");
#elif defined(S4_USE_MODULAR_SIEVE)
    fprintf(stderr,"s4: common square-residue sieve enabled; ext_cand and ext_sqrt count work after this sieve\n");
#else
    fprintf(stderr,"s4: ext_sqrt counts the roots that reach the exact square tests\n");
#endif
    u64 total_chunks=0;
    for(int t=0;t<nthreads;t++){
        total_chunks += (st[t].region_hi-st[t].region_lo + W-1)/W;
        if(rs==1) fprintf(stderr,"  thread %2d resumes at S=%llu (region end %llu)\n",t,(unsigned long long)st[t].region_lo,(unsigned long long)st[t].region_hi);
        publish_progress(&st[t],st[t].region_lo,0);
        if(pthread_create(&th[t],NULL,worker,&st[t])!=0) fatal("pthread_create failed");
    }
    double t0=now_sec();
    int last_report=-1, last_ckpt=-1;
    for(;;){
        u64 done=0,s4=0,s5=0,s6=0;
        pthread_mutex_lock(&progress_mtx);
        for(int t=0;t<nthreads;t++){
            done+=published[t].chunks_done;
            s4+=published[t].counts[4]; s5+=published[t].counts[5]; s6+=published[t].counts[6];
        }
        pthread_mutex_unlock(&progress_mtx);
        if(done>=total_chunks) break;
#ifdef S4_CAPPED
        if(stop_at && time(NULL)>=stop_at) break;
#endif
        sleep(1);
        double el=now_sec()-t0;
        int cslot=(int)el/5;
        if(cslot!=last_ckpt){ last_ckpt=cslot; write_ckpt(st,0); }
        int slot=(int)el/30;
        if(slot!=last_report && slot>0){
            last_report=slot;
            fprintf(stderr,"[%.0fs] chunks %llu/%llu  4-sets %llu  5-sets %llu  6-sets %llu\n",el,(unsigned long long)done,(unsigned long long)total_chunks,(unsigned long long)s4,(unsigned long long)s5,(unsigned long long)s6);
            fflush(stderr);
        }
    }
    for(int t=0;t<nthreads;t++) pthread_join(th[t],NULL);
#ifdef S4_CAPPED
    for(int t=0;t<nthreads;t++) if(published[t].next_S0!=st[t].region_hi){
        write_ckpt(st,0);
        fprintf(stderr,"Deadline reached; partial capped checkpoint saved.\n");
        return 75;
    }
#endif
    double el=now_sec()-t0;
    write_ckpt(st,1);
    stats_t tot; memset(&tot,0,sizeof tot);
    for(int t=0;t<nthreads;t++){
        tot.S_done+=st[t].S_done; tot.pairs+=st[t].pairs; tot.S_ge3+=st[t].S_ge3; tot.triples+=st[t].triples;
        tot.sets4+=st[t].sets4; tot.sets5+=st[t].sets5; tot.sets6+=st[t].sets6; tot.ext_cand+=st[t].ext_cand; tot.ext_sqrt+=st[t].ext_sqrt; tot.multi+=st[t].multi;
        if(st[t].max_reps>tot.max_reps) tot.max_reps=st[t].max_reps;
        if(st[t].max_divisors>tot.max_divisors) tot.max_divisors=st[t].max_divisors;
        if(st[t].max_extensions>tot.max_extensions) tot.max_extensions=st[t].max_extensions;
        for(int i=0;i<100;i++) tot.hist5[i]+=st[t].hist5[i];
        fprintf(stderr,"  thread %2d: S [%llu,%llu) 4-sets %llu 5-sets %llu  %.1fs\n",t,(unsigned long long)st[t].region_lo,(unsigned long long)st[t].region_hi,(unsigned long long)st[t].sets4,(unsigned long long)st[t].sets5,st[t].secs);
    }
    fprintf(stderr,"TOTAL: S_done=%llu pairs=%llu S_ge3=%llu triples=%llu 4-sets=%llu 5-sets=%llu 6-sets=%llu multi-ext-4sets=%llu ext_cand=%llu ext_sqrt=%llu  wall=%.1fs%s\n",
        (unsigned long long)tot.S_done,(unsigned long long)tot.pairs,(unsigned long long)tot.S_ge3,(unsigned long long)tot.triples,(unsigned long long)tot.sets4,(unsigned long long)tot.sets5,(unsigned long long)tot.sets6,(unsigned long long)tot.multi,(unsigned long long)tot.ext_cand,(unsigned long long)tot.ext_sqrt,el,
        rs==1?" (counters cumulative over resumed runs; wall time of this run only)":"");
    fprintf(stderr,"5-sets by log2(largest element)%s:", rs==1?" (this run only)":"");
    for(int i=0;i<100;i++) if(tot.hist5[i]) fprintf(stderr," %d:%llu",i,(unsigned long long)tot.hist5[i]);
    fprintf(stderr,"\n");
    fprintf(stderr,"CAPACITY: reps=%llu/%d divisors=%llu/%d extensions=%llu/%d%s\n",
        (unsigned long long)tot.max_reps,S4_MAX_REPS,(unsigned long long)tot.max_divisors,S4_MAX_DIVS,
        (unsigned long long)tot.max_extensions,S4_MAX_EXT,rs==1?" (maxima this resumed invocation only)":"");
    if(out_fp!=stdout) fclose(out_fp);
    free(published); free(th); free(st);
    return 0;
}
