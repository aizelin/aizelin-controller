/* Boucle fermee : plante x' = x + (v + u + d), commande u = ctl_step (C produit du code bedrock2), perturbation et commande
   nominale pseudo-aleatoires (xorshift, memes suites que ref.py).  Une ligne par pas : x v u.  Sous qemu-user. */
#include <stdint.h>
#include <stddef.h>

void *memcpy(void *d, const void *s, unsigned long n) {
  uint8_t *p = d; const uint8_t *q = s;
  while (n--) *p++ = *q++;
  return d;
}

#include "../../src/controller.gen.c"

static void put(const char *s, unsigned long n) {
  register long a0 __asm__("a0") = 1;
  register long a1 __asm__("a1") = (long)s;
  register long a2 __asm__("a2") = (long)n;
  register long a7 __asm__("a7") = 64;
  __asm__ volatile("ecall" : "+r"(a0) : "r"(a1), "r"(a2), "r"(a7) : "memory");
}

static void num(int32_t v, char end) {
  char b[16]; int i = 15;
  uint32_t u = v < 0 ? (uint32_t)0 - (uint32_t)v : (uint32_t)v;
  b[i] = end;
  do { b[--i] = (char)('0' + u % 10); u /= 10; } while (u);
  if (v < 0) b[--i] = '-';
  put(b + i, (unsigned long)(16 - i));
}

static uint32_t rng = 2463534242u;
static int32_t pick(int32_t lo, int32_t hi) {
  rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
  return lo + (int32_t)(rng % (uint32_t)(hi - lo + 1));
}

/* (L, U, D) : hypotheses des theoremes verifiees par ref.py */
static const int32_t sets[][3] = { {100, 5, 2}, {1000, 20, 7}, {32767, 8191, 1000}, {32767, 3, 2}, {400, 8191, 100}, {32767, 8191, 0} };

int main(void) {
  for (int k = 0; k < (int)(sizeof(sets) / sizeof(sets[0])); k++) {
    int32_t L = sets[k][0], U = sets[k][1], D = sets[k][2];
    int32_t st[4] = { L / 2, 0, 0, 0 };
    int32_t bias = U;
    for (int i = 0; i < 3000; i++) {
      if (i % 97 == 0) bias = -bias;
      int32_t c = pick(0, 9);
      st[2] = c < 7 ? bias : c == 7 ? pick(-2 * U, 2 * U) : c == 8 ? 2147483647 : (int32_t)0x80000000u;
      ctl_step((br_word_t)(uintptr_t)st, (br_word_t)L, (br_word_t)U, (br_word_t)D);
      int32_t d = pick(0, 9) < 8 ? (bias > 0 ? D : -D) : pick(-D, D);
      st[1] = st[1] + st[3] + d;
      st[0] = st[0] + st[1];
      num(st[0], ' '); num(st[1], ' '); num(st[3], '\n');
      if (st[0] < 0 || st[0] > L) { put("HORS PISTE\n", 11); return 1; }
    }
  }
  return 0;
}
