/* Harnais pour le RTL : appelle ctl_step (binaire du compilateur de bedrock2, placé à CODE_BASE) sur les cas rangés à
   DATA par gen.py.  Format : nombre de groupes, puis pour chacun L, U, D, mode, n, x0, v0 et n enregistrements de 4 mots.
   mode 0 : [x, v, nominale, commande] (un appel par enregistrement) ; mode 1, boucle fermée : [perturbation, -, nominale,
   commande], l'état évolue ici selon la commande calculée par le processeur et y est réécrit.
   mark change avant et après chaque appel : le banc en déduit les cycles. */
typedef unsigned int u32;
extern u32 callb(u32 fn, u32 a0, u32 a1, u32 a2, u32 a3);
extern void stub(void);
volatile u32 mark, done_flag;
static u32 seq;

static void call(u32 fn, u32 *st, u32 L, u32 U, u32 D) {
  mark = ++seq;
  callb(fn, (u32)st, L, U, D);
  mark = ++seq;
}

int main(void) {
  u32 *p = (u32 *)0x4000;
  u32 ng = *p++;
  call((u32)stub, p, 0, 0, 0);
  for (u32 g = 0; g < ng; g++) {
    u32 L = p[0], U = p[1], D = p[2], mode = p[3], n = p[4], x = p[5], v = p[6];
    p += 7;
    for (u32 i = 0; i < n; i++, p += 4) {
      u32 d = p[0];
      if (mode) { p[0] = x; p[1] = v; }
      call(CODE_BASE + CTL_STEP, p, L, U, D);
      if (mode) { v += p[3] + d; x += v; }
    }
  }
  done_flag = 1;
  for (;;) ;
}
