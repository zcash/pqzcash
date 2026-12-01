/* Modular multiplication rates on one core at three moduli, for the question of whether a
 * commitment modulus narrower than 64 bits would make Kishu's commitments cheaper.
 *
 * Each case multiplies two arrays pointwise modulo its prime, the shape of the inner loop of
 * a matrix-vector product or a number-theoretic transform, over arrays that fit the first
 * level of cache:
 *
 *   q64      2^64 - 59, scalar, by the 128-bit product and two folds of the high word by 59;
 *   q50      2^50 - 27, in double-precision floating point: the exact product as a pair by a
 *            fused multiply-add, a quotient estimate from the high part, and the remainder by
 *            a second fused multiply-add, which is exact because the remainder is an integer
 *            below 2^52. Scalar code, and two lanes a register with NEON;
 *   q32      2^32 - 99, by the 64-bit product and two folds of the high word by 99. Scalar
 *            code, and four lanes a register with NEON.
 *
 * What "scalar code" compiles to is the compiler's choice. Apple clang 17 at -O3 for an M4
 * turns the q50 loop into the same two-lane NEON instructions as the hand-written one, and
 * leaves the q32 loop scalar, unrolled four times; the assembly shows which
 * (clang -O3 -mcpu=native -S). So the two q50 rates measure one loop, and the two q32 rates
 * measure scalar code against vector code.
 *
 * Every case is checked against a reference computed with 128-bit integers. The rates are
 * throughput, not latency: a prover's loops are limited by throughput.
 *
 * Build and run (one core, the machine idle, a laptop on mains):
 *   clang -O3 -mcpu=native -o work/modmul-bench scripts/modmul-bench.c
 *   work/modmul-bench [repetitions]
 * Prints the nanoseconds a multiplication for each case, the best of the repetitions, and
 * each case's rate relative to q64's. The NEON cases need an AArch64 processor.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#if defined(__aarch64__)
#include <arm_neon.h>
#endif

#define N 4096
#define P64 0xFFFFFFFFFFFFFFC5ull /* 2^64 - 59 */
#define P50 1125899906842597ull   /* 2^50 - 27 */
#define P32 4294967197u           /* 2^32 - 99 */

static uint64_t rng_state = 0x9E3779B97F4A7C15ull;
static uint64_t rng(void) {
    uint64_t z = (rng_state += 0x9E3779B97F4A7C15ull);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ull;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBull;
    return z ^ (z >> 31);
}

static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec + 1e-9 * t.tv_nsec;
}

/* q64: scalar. */
static inline uint64_t mul64(uint64_t a, uint64_t b) {
    __uint128_t t = (__uint128_t)a * b;
    t = (__uint128_t)(uint64_t)(t >> 64) * 59 + (uint64_t)t;
    uint64_t lo = (uint64_t)t, hi = (uint64_t)(t >> 64);
    uint64_t r = lo + hi * 59;
    r += (r < lo) ? 59 : 0;
    return r >= P64 ? r - P64 : r;
}
__attribute__((noinline)) static void run64(uint64_t *c, const uint64_t *a, const uint64_t *b) {
    for (int i = 0; i < N; i++) c[i] = mul64(a[i], b[i]);
}

/* q50: doubles. */
static const double P50D = (double)P50, U50 = 1.0 / (double)P50;
static inline double mul50(double a, double b) {
    double h = a * b;
    double l = __builtin_fma(a, b, -h);
    double q = __builtin_floor(h * U50);
    double r = __builtin_fma(-q, P50D, h) + l;
    r = r < 0 ? r + P50D : r;
    return r >= P50D ? r - P50D : r;
}
__attribute__((noinline)) static void run50(double *c, const double *a, const double *b) {
    for (int i = 0; i < N; i++) c[i] = mul50(a[i], b[i]);
}
#if defined(__aarch64__)
__attribute__((noinline)) static void run50_neon(double *c, const double *a, const double *b) {
    const float64x2_t p = vdupq_n_f64(P50D), u = vdupq_n_f64(U50), zero = vdupq_n_f64(0);
    for (int i = 0; i < N; i += 2) {
        float64x2_t x = vld1q_f64(a + i), y = vld1q_f64(b + i);
        float64x2_t h = vmulq_f64(x, y);
        float64x2_t l = vfmaq_f64(vnegq_f64(h), x, y);
        float64x2_t q = vrndmq_f64(vmulq_f64(h, u));
        float64x2_t r = vaddq_f64(vfmsq_f64(h, q, p), l);
        r = vbslq_f64(vcltq_f64(r, zero), vaddq_f64(r, p), r);
        r = vbslq_f64(vcgeq_f64(r, p), vsubq_f64(r, p), r);
        vst1q_f64(c + i, r);
    }
}
#endif

/* q32. */
static inline uint32_t mul32(uint32_t a, uint32_t b) {
    uint64_t t = (uint64_t)a * b;
    t = (t >> 32) * 99 + (uint32_t)t;
    t = (t >> 32) * 99 + (uint32_t)t;
    return t >= P32 ? (uint32_t)(t - P32) : (uint32_t)t;
}
__attribute__((noinline)) static void run32(uint32_t *c, const uint32_t *a, const uint32_t *b) {
    for (int i = 0; i < N; i++) c[i] = mul32(a[i], b[i]);
}
#if defined(__aarch64__)
static inline uint64x2_t fold32(uint64x2_t t) {
    const uint64x2_t mask = vdupq_n_u64(0xFFFFFFFFull);
    const uint32x2_t k = vdup_n_u32(99);
    return vaddq_u64(vmull_u32(vshrn_n_u64(t, 32), k), vandq_u64(t, mask));
}
static inline uint32x2_t reduce32(uint64x2_t t) {
    const uint64x2_t p = vdupq_n_u64(P32);
    t = fold32(fold32(t));
    t = vbslq_u64(vcgeq_u64(t, p), vsubq_u64(t, p), t);
    return vmovn_u64(t);
}
__attribute__((noinline)) static void run32_neon(uint32_t *c, const uint32_t *a, const uint32_t *b) {
    for (int i = 0; i < N; i += 4) {
        uint32x4_t x = vld1q_u32(a + i), y = vld1q_u32(b + i);
        uint32x2_t lo = reduce32(vmull_u32(vget_low_u32(x), vget_low_u32(y)));
        uint32x2_t hi = reduce32(vmull_high_u32(x, y));
        vst1q_u32(c + i, vcombine_u32(lo, hi));
    }
}
#endif

static double best;
#define TIME(reps, call)                                   \
    do {                                                   \
        best = 1e30;                                       \
        for (int rep = 0; rep < (reps); rep++) {           \
            double t0 = now();                             \
            for (int k = 0; k < 2000; k++) call;           \
            double dt = (now() - t0) / (2000.0 * N) * 1e9; \
            if (dt < best) best = dt;                      \
        }                                                  \
    } while (0)

int main(int argc, char **argv) {
    int reps = argc > 1 ? atoi(argv[1]) : 20;
    static uint64_t a64[N], b64[N], c64[N];
    static double a50[N], b50[N], c50[N];
    static uint32_t a32[N], b32[N], c32[N];
    for (int i = 0; i < N; i++) {
        a64[i] = rng() % P64, b64[i] = rng() % P64;
        a50[i] = (double)(rng() % P50), b50[i] = (double)(rng() % P50);
        a32[i] = (uint32_t)(rng() % P32), b32[i] = (uint32_t)(rng() % P32);
    }
    /* Checks against 128-bit integers. */
    run64(c64, a64, b64);
    run50(c50, a50, b50);
    run32(c32, a32, b32);
    for (int i = 0; i < N; i++) {
        if (c64[i] != (uint64_t)((__uint128_t)a64[i] * b64[i] % P64)) return puts("q64 wrong"), 1;
        if ((uint64_t)c50[i] != (uint64_t)((__uint128_t)(uint64_t)a50[i] * (uint64_t)b50[i] % P50))
            return puts("q50 wrong"), 1;
        if (c32[i] != (uint32_t)((uint64_t)a32[i] * b32[i] % P32)) return puts("q32 wrong"), 1;
    }
#if defined(__aarch64__)
    static double d50[N];
    static uint32_t d32[N];
    run50_neon(d50, a50, b50);
    run32_neon(d32, a32, b32);
    if (memcmp(d50, c50, sizeof c50)) return puts("q50 NEON wrong"), 1;
    if (memcmp(d32, c32, sizeof c32)) return puts("q32 NEON wrong"), 1;
#endif
    double t64, t;
    TIME(reps, run64(c64, a64, b64));
    t64 = best;
    printf("%-22s %7.3f ns  %5.2f of q64\n", "q64 scalar", t64, 1.0);
    TIME(reps, run50(c50, a50, b50));
    t = best;
    printf("%-22s %7.3f ns  %5.2f of q64\n", "q50 doubles, scalar", t, t / t64);
#if defined(__aarch64__)
    TIME(reps, run50_neon(c50, a50, b50));
    t = best;
    printf("%-22s %7.3f ns  %5.2f of q64\n", "q50 doubles, NEON", t, t / t64);
#endif
    TIME(reps, run32(c32, a32, b32));
    t = best;
    printf("%-22s %7.3f ns  %5.2f of q64\n", "q32 scalar", t, t / t64);
#if defined(__aarch64__)
    TIME(reps, run32_neon(c32, a32, b32));
    t = best;
    printf("%-22s %7.3f ns  %5.2f of q64\n", "q32 NEON", t, t / t64);
#endif
    return 0;
}
