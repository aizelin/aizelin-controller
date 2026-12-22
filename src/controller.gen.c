// Generated from Bedrock code. Avoid editing directly.
#include <stdint.h>
#include <string.h>
#include <assert.h>

#define BR_WORD_MAX UINTPTR_MAX
typedef uintptr_t br_word_t;
typedef intptr_t br_signed_t;

static_assert(sizeof(br_word_t) == sizeof(br_signed_t), "signed size");
static_assert(UINTPTR_MAX <= BR_WORD_MAX, "pointer fits in int");
static_assert(~(br_signed_t)0 == -(br_signed_t)1, "two's complement");

#if __STDC_VERSION__ >= 202311L && __has_include(<stdbit.h>)
  #include <stdbit.h>
  static_assert(__STDC_ENDIAN_NATIVE__ == __STDC_ENDIAN_LITTLE__, "little-endian");
#elif defined(__GNUC__) && defined(__BYTE_ORDER__) && defined(__ORDER_LITTLE_ENDIAN__)
  static_assert(__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__, "little-endian");
#elif defined(_MSC_VER) && !defined(__clang__) &&                              \
    (defined(_M_IX86) || defined(_M_X64) || defined(_M_ARM) || defined(_M_ARM64))
  // these MSVC targets are little-endian
#else
  #error "failed to confirm that target is little-endian"
#endif

// "An object shall have its stored value accessed only ... a character type."
static inline br_word_t _br_load1(br_word_t a) {
  return *((uint8_t *)a);
}

static inline br_word_t _br_load2(br_word_t a) {
  uint16_t r = 0;
  memcpy(&r, (void *)a, sizeof(r));
  return r;
}

static inline br_word_t _br_load4(br_word_t a) {
  uint32_t r = 0;
  memcpy(&r, (void *)a, sizeof(r));
  return r;
}

static inline br_word_t _br_load(br_word_t a) {
  br_word_t r = 0;
  memcpy(&r, (void *)a, sizeof(r));
  return r;
}

static inline void _br_store1(br_word_t a, uint8_t v) {
  *((uint8_t *)a) = v;
}

static inline void _br_store2(br_word_t a, uint16_t v) {
  memcpy((void *)a, &v, sizeof(v));
}

static inline void _br_store4(br_word_t a, uint32_t v) {
  memcpy((void *)a, &v, sizeof(v));
}

static inline void _br_store(br_word_t a, br_word_t v) {
  memcpy((void *)a, &v, sizeof(v));
}

static inline br_word_t _br_mulhuu(br_word_t a, br_word_t b) {
  #if BR_WORD_MAX == UINT32_MAX
	  return ((uint64_t)a * b) >> 32;
  #elif BR_WORD_MAX == UINT64_MAX && (defined(__GNUC__) || defined(__clang__))
    return ((unsigned __int128)a * b) >> 64;
  #elif defined(_M_X64)
    uint64_t hi;
    _umul128(a, b, &hi);
    return hi;
  #elif defined(_M_ARM64)
    return __umulh(a, b);
  #else
    // See full_mul.v
    br_word_t hh, lh, hl, low, second_halfword_w_oflow, n, ll, M;
    n = ((((0u-(br_word_t)0x1)>>27)&0x3f)+0x1)>>1;
    M = ((br_word_t)0x1<<n)-0x1;
    ll = (a&M)*(b&M);
    lh = (a&M)*(b>>n);
    hl = (a>>n)*(b&M);
    hh = (a>>n)*(b>>n);
    second_halfword_w_oflow = ((ll>>n)+(lh&M))+(hl&M);
    return ((hh+(lh>>n))+(hl>>n))+(second_halfword_w_oflow>>n);
  #endif
}

static inline br_word_t _br_divu(br_word_t a, br_word_t b) {
  if (!b) return -1;
  return a/b;
}

static inline br_word_t _br_remu(br_word_t a, br_word_t b) {
  if (!b) return a;
  return a%b;
}

static br_word_t ctl_sat(br_word_t c, br_word_t u);
static br_word_t ctl_ok(br_word_t x, br_word_t v, br_word_t r, br_word_t l, br_word_t um, br_word_t dm);
static br_word_t ctl_cmd(br_word_t x, br_word_t v, br_word_t un, br_word_t l, br_word_t um, br_word_t dm);
static void ctl_step(br_word_t st, br_word_t l, br_word_t um, br_word_t dm);

br_word_t ctl_dist(br_word_t w, br_word_t b) {
  br_word_t s, n;
  s = (br_word_t)0;
  if ((br_word_t)((br_signed_t)(br_word_t)0<(br_signed_t)w)) {
    n = _br_divu(w, b);
    s = (n*w)-(b*((n*(n+1))>>1));
  } else {
    /*skip*/
  }
  return s;
}

static br_word_t ctl_sat(br_word_t c, br_word_t u) {
  br_word_t r;
  r = c;
  if ((br_word_t)((br_signed_t)u<(br_signed_t)r)) {
    r = u;
  } else {
    /*skip*/
  }
  if ((br_word_t)((br_signed_t)r<(br_signed_t)((br_word_t)0-u))) {
    r = (br_word_t)0-u;
  } else {
    /*skip*/
  }
  return r;
}

static br_word_t ctl_ok(br_word_t x, br_word_t v, br_word_t r, br_word_t l, br_word_t um, br_word_t dm) {
  br_word_t b, w, s, ok;
  b = um-dm;
  w = (v+r)+dm;
  s = ctl_dist(w, b);
  ok = (br_word_t)1;
  if ((br_word_t)((br_signed_t)l<(br_signed_t)((x+w)+s))) {
    ok = (br_word_t)0;
  } else {
    /*skip*/
  }
  w = (v+r)-dm;
  s = ctl_dist((br_word_t)0-w, b);
  if ((br_word_t)((br_signed_t)(x+w)<(br_signed_t)s)) {
    ok = (br_word_t)0;
  } else {
    /*skip*/
  }
  return ok;
}

static br_word_t ctl_cmd(br_word_t x, br_word_t v, br_word_t un, br_word_t l, br_word_t um, br_word_t dm) {
  br_word_t ok, r, t;
  r = ctl_sat(un, um);
  ok = ctl_ok(x, v, r, l, um, dm);
  if ((br_word_t)(ok==(br_word_t)0)) {
    t = dm;
    if ((br_word_t)((br_signed_t)l<(br_signed_t)(x+x))) {
      t = (br_word_t)0-dm;
    } else {
      /*skip*/
    }
    r = ctl_sat(t-v, um);
  } else {
    /*skip*/
  }
  return r;
}

static void ctl_step(br_word_t st, br_word_t l, br_word_t um, br_word_t dm) {
  br_word_t x, v, un, r;
  x = _br_load4(st);
  v = _br_load4(st+4);
  un = _br_load4(st+8);
  r = ctl_cmd(x, v, un, l, um, dm);
  _br_store4(st+12, r);
}
